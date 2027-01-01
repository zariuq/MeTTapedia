module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS
public import Mettapedia.GSLT.LanguageDef.EquationStepBound
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck

@[expose] public section

/-!
# Controls: the restriction exchange under its declaration and under the capture convention

CCS, CCS with replication and with recursion, and mobile ambients with restriction and with communication exchange two
restrictions, `ν x0. ν x1. P = ν x1. ν x0. P`. Read under the declaration of its core row, the exchange relates a
process to the process with the references of its body to the two restricted names exchanged. Read by the capture
convention — the canonical presentation without declarations (`ccsCapture`, `ccsRepCapture`, `ccsRecCapture`,
`ambientCommCapture`, `ambientNuCapture`), since elaboration declares the exchange — it relates a process only to
itself.

* **Positive: the declared run exchanges the restricted names.** The compiled run of each calculus with the
  declarations of its core rows moves in one move, by the exchange at the root, from the row of
  `ν x. ν y. {x.0, ~y.0}` to the row of `ν x. ν y. {y.0, ~x.0}` (`ccs_declared_exchanges`,
  `ccsRep_declared_exchanges`, `ccsRec_declared_exchanges`), and from the row of `ν x. ν y. {open x. 0, y[0]}` to the
  row of `ν x. ν y. {open y. 0, x[0]}` (`ambientComm_declared_exchanges`, `ambientNu_declared_exchanges`).
* **Negative: the capture convention reads the exchange as the identity.** The authored exchange's sides differ only in
  the display names of their binders (`ccs_exchange_capture`, …). Every sorted equation instance of the capture
  reading from the source, at every binder context and sort, is the source itself
  (`ccs_capture_instances_identity`, …, by `EquationStepBound.reduct_mem_of_instance`): the exchange is the one equation
  whose matched side matches it, and its two sides are one pattern. In mobile ambients with communication the law of the
  empty capability path, `ε : P = P`, read backwards, matches every process too, so there an instance from the source is
  the source or the source under `ε` (`ambientComm_capture_instances_identity`).
* **Negative: no move of the capture convention exchanges the restricted names.** No sorted step leaves the source,
  its action and coaction, or its opening and ambient, being on different names; and the bound on sorted equation
  steps (`EquationStepBound.stepBound`) relates the source and the exchanged process in neither direction: they differ
  at the two names, and no instance of an equation or law of a collection at one place rewrites one into the other.
  So the compiled run of the capture reading has no move from the row of the source to the row of the exchanged
  process (`ccs_capture_no_exchange_move`, …), while the declared run has one.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises rewriteAt)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationInstance SortedEquationContextStep)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (orientationScope)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (declaredTyping_of_check)
open Mettapedia.GSLT.LanguageDef.EquationStepBound (no_contextStep instanceReducts reduct_mem_of_instance)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open DemandTransformation (Moves)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open TypedEquations
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (procSort)
open Mettapedia.GSLT.Corpus (ccs ccsCanonical ccsRep ccsRepCanonical ccsRec
  ccsRecSignatures ccsRecCanonical ambientComm ambientCommCanonical ambientNu
  ambientNuCanonical)
open CompiledGSLT (RunsAsSortedGSLT compile_correct)
open TypedEquationsProcessCalculi (cNu cPar cAct cCoAct unmatched_rewriteAt congruences_rewriteAt
  no_sortedStep_of_rewriteAt ccsDeclaredCanonical ccs_compiledGSLT)
open TypedEquationsAmbients (aZero aPar aNu aOpen aAmb ambientCommDeclaredCanonical ambientComm_compiledGSLT
  ambientNuDeclaredCanonical ambientNu_compiledGSLT)
open TypedEquationsReplicatedCCS (ccsRepDeclaredCanonical ccsRep_compiledGSLT)
open TypedEquationsRecursiveCCS (ccsRecDeclaredCanonical ccsRec_compiledGSLT)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The processes of the controls -/

/-- `ν x. ν y. {x.0, ~y.0}`: an action on the outer restricted name beside a coaction on the inner one. -/
def outerAction : Pattern := cNu (cNu (cPar [cAct 1, cCoAct 0]))

/-- `ν x. ν y. {y.0, ~x.0}`: the body of `outerAction` with its references to the two restricted names exchanged. -/
def innerAction : Pattern := cNu (cNu (cPar [cAct 0, cCoAct 1]))

/-- `ν x. ν y. {open x. 0, y[0]}`: an opening by the outer restricted name beside an ambient named by the inner one. -/
def outerOpening : Pattern := aNu (aNu (aPar [aOpen 1, aAmb 0]))

/-- `ν x. ν y. {open y. 0, x[0]}`: the body of `outerOpening` with its references to the two restricted names
exchanged. -/
def innerOpening : Pattern := aNu (aNu (aPar [aOpen 0, aAmb 1]))

/-- **No step leaves `ν x. ν y. {x.0, ~y.0}`** in a calculus whose rules match the action and the coaction nowhere,
and match the bag and the restrictions only through a congruence on a component or on the body: the action and the
coaction are on different names. -/
theorem outerAction_rewriteAt {language : LanguageDef.Source}
    (guards : ∀ value ∈ [cAct 1, cCoAct 0], ∀ rule ∈ language.rewrites, matchPattern rule.left value = [])
    (bag : ∀ rule ∈ language.rewrites, ∀ bindings ∈ matchPatternForRule language rule (cPar [cAct 1, cCoAct 0]),
      rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧
        applyBindings bindings (.fvar "S") ∈ [cAct 1, cCoAct 0])
    (inner : ∀ rule ∈ language.rewrites,
      ∀ bindings ∈ matchPatternForRule language rule (cNu (cPar [cAct 1, cCoAct 0])),
        rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧
          applyBindings bindings (.fvar "S") ∈ [cPar [cAct 1, cCoAct 0]])
    (outer : ∀ rule ∈ language.rewrites, ∀ bindings ∈ matchPatternForRule language rule outerAction,
      rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧
        applyBindings bindings (.fvar "S") ∈ [cNu (cPar [cAct 1, cCoAct 0])])
    (fuel : Nat) : rewriteAt (engineBasePremises RelationEnv.empty) language fuel outerAction = [] := by
  have parallel := congruences_rewriteAt bag fun value inside => unmatched_rewriteAt (guards value inside)
  have restricted := congruences_rewriteAt inner fun value inside => by
    simp only [List.mem_singleton] at inside
    subst inside
    exact parallel
  exact congruences_rewriteAt outer (fun value inside => by
    simp only [List.mem_singleton] at inside
    subst inside
    exact restricted) fuel

/-- **No step leaves `ν x. ν y. {open x. 0, y[0]}`** in a calculus whose rules match the opening and `0` nowhere, and
match the ambient, the bag and the restrictions only through a congruence on its body, a component or the body: the
opening and the ambient are on different names. -/
theorem outerOpening_rewriteAt {language : LanguageDef.Source}
    (stuck : ∀ value ∈ [aOpen 1, aZero], ∀ rule ∈ language.rewrites, matchPattern rule.left value = [])
    (ambient : ∀ rule ∈ language.rewrites, ∀ bindings ∈ matchPatternForRule language rule (aAmb 0),
      rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧ applyBindings bindings (.fvar "S") ∈ [aZero])
    (bag : ∀ rule ∈ language.rewrites, ∀ bindings ∈ matchPatternForRule language rule (aPar [aOpen 1, aAmb 0]),
      rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧
        applyBindings bindings (.fvar "S") ∈ [aOpen 1, aAmb 0])
    (inner : ∀ rule ∈ language.rewrites,
      ∀ bindings ∈ matchPatternForRule language rule (aNu (aPar [aOpen 1, aAmb 0])),
        rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧
          applyBindings bindings (.fvar "S") ∈ [aPar [aOpen 1, aAmb 0]])
    (outer : ∀ rule ∈ language.rewrites, ∀ bindings ∈ matchPatternForRule language rule outerOpening,
      rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧
        applyBindings bindings (.fvar "S") ∈ [aNu (aPar [aOpen 1, aAmb 0])])
    (fuel : Nat) : rewriteAt (engineBasePremises RelationEnv.empty) language fuel outerOpening = [] := by
  have zero := unmatched_rewriteAt (stuck aZero (by simp))
  have named := congruences_rewriteAt ambient fun value inside => by
    simp only [List.mem_singleton] at inside
    subst inside
    exact zero
  have parallel := congruences_rewriteAt bag fun value inside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact unmatched_rewriteAt (stuck _ (by simp))
    · exact named
  have restricted := congruences_rewriteAt inner fun value inside => by
    simp only [List.mem_singleton] at inside
    subst inside
    exact parallel
  exact congruences_rewriteAt outer (fun value inside => by
    simp only [List.mem_singleton] at inside
    subst inside
    exact restricted) fuel

/-- **A canonical presentation read by the capture convention**: its equations without declarations.
Elaboration declares the restriction exchange, so a calculus's canonical presentation is not its capture reading. -/
def captureReading (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with «equations» := language.equations.map fun equation => { equation with bindings := none } }

/-! ## CCS -/

/-- **CCS read by the capture convention**: its canonical presentation, its equations without declarations. -/
def ccsCapture : LanguageDef.Source := captureReading ccsCanonical

/-- **The compiled run of CCS read by the capture convention is its sorted GSLT**, a corollary of the checks
(`CompiledGSLT.compile_correct`); its binders carry no display names, so it is its own canonical presentation. -/
theorem ccs_capture_compiledGSLT : RunsAsSortedGSLT RelationEnv.empty ccsCapture ccsCapture procSort [] :=
  compile_correct (by decide +kernel) (by decide_cbv) (empty_rows _ _) (EquationRules.Controls.empty_dataRows _)

/-- **Negative: the authored exchange is the identity under the capture convention.** Its sides, `ν x0. ν x1. P` and
`ν x1. ν x0. P`, differ only in the display names of their binders; erased, they are one pattern, so read by the
capture convention the exchange relates a process only to itself. -/
theorem ccs_exchange_capture : ∀ e ∈ ccs.equations, e.name = "RestrictionExchange@0" →
    e.left ≠ e.right ∧ e.left.eraseBinderMetadata = e.right.eraseBinderMetadata := by
  decide_cbv

/-- **The exchange under its declaration exchanges the two names**: `ν x. ν y. {x.0, ~y.0}` is `ν x. ν y. {y.0, ~x.0}`,
the declaration giving `P` its two binders exchanged on the right. -/
theorem ccs_declared_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) ccsDeclaredCanonical [] procSort outerAction
      innerAction :=
  ⟨0, .declared (equation := ccsDeclaredCanonical.equations[1]'(by decide +kernel)) (orientation := .forward)
    (scope := orientationScope ccsDeclaredCanonical
      (ccsDeclaredCanonical.equations[1]'(by decide +kernel)) .forward procSort)
    (spec := TotalityControls.exchangeDeclaration) (bindings := [("P", cPar [cAct 1, cCoAct 0])])
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel)
    (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- The canonical CCS elaboration retains the declaration that exchanges the two bound names. -/
theorem ccs_canonical_exchange_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) ccsCanonical [] procSort outerAction
      innerAction := by
  exact ccs_declared_instance

/-- **Positive: the declared run exchanges the restricted names in one move**: the compiled run of CCS, its equations
carrying the declarations of its core rows, moves from the row of `ν x. ν y. {x.0, ~y.0}` to the row of
`ν x. ν y. {y.0, ~x.0}`, by the exchange at the root. -/
theorem ccs_declared_exchanges : ∃ program, clausesOf ccsDeclaredCanonical [] = .ok program ∧
    Moves (premiseRelations RelationEnv.empty ccsDeclaredCanonical) program moves
      (placeRow [] procSort outerAction) (placeRow [] procSort innerAction) := by
  obtain ⟨program, computed, -, compiled⟩ := ccs_compiledGSLT
  have source : OpenPatternWellSorted ccsDeclaredCanonical FreeTypeContext.empty [] procSort outerAction :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have step :
      SortedEquationContextStep (engineBasePremises RelationEnv.empty) ccsDeclaredCanonical [] procSort
        outerAction innerAction :=
    .inContext .hole (.here source.1) (representationCompatible_apply "CNu" "CNu" _ _)
      (.inl ccs_declared_instance)
  exact ⟨program, computed, ((compiled nil_mem_collectionFreeContexts_empty).1 ⟨_, source⟩ _).mpr
    ⟨⟨innerAction, checkOpenPatternWellSorted_sound (by decide +kernel)⟩, rfl, .inr (.inl step)⟩⟩

/-- **Negative: under the capture convention every sorted equation instance from `ν x. ν y. {x.0, ~y.0}` is the
identity**, at every binder context and sort: the exchange is the one equation whose matched side matches it, and its
two sides are one pattern. -/
theorem ccs_capture_instances_identity {bound : List TypeExpr} {type : TypeExpr} {target : Pattern}
    (instance' :
      SortedEquationInstance (engineBasePremises RelationEnv.empty) ccsCapture bound type outerAction
        target) :
    target = outerAction := by
  have fixed : ∀ reduct ∈ instanceReducts ccsCapture outerAction, reduct = some outerAction := by
    decide +kernel
  exact Option.some.inj (fixed _ (reduct_mem_of_instance (by decide +kernel) instance'))


/-- **Negative: no move of the capture convention exchanges the restricted names.** No sorted step leaves
`ν x. ν y. {x.0, ~y.0}`, and no sorted equation step relates it to `ν x. ν y. {y.0, ~x.0}` in either direction
(`EquationStepBound.no_contextStep`); so the compiled run of the capture reading has no move from the first row
to the second, which the declared run makes (`ccs_declared_exchanges`). -/
theorem ccs_capture_no_exchange_move : ∃ program, clausesOf ccsCapture [] = .ok program ∧
    ¬ Moves (premiseRelations RelationEnv.empty ccsCapture) program moves (placeRow [] procSort outerAction)
      (placeRow [] procSort innerAction) := by
  obtain ⟨program, computed, -, compiled⟩ := ccs_capture_compiledGSLT
  refine ⟨program, computed, fun moved => ?_⟩
  obtain ⟨⟨target, _⟩, same, move⟩ := ((compiled nil_mem_collectionFreeContexts_empty).1
    ⟨outerAction, checkOpenPatternWellSorted_sound (by decide +kernel)⟩ _).mp moved
  obtain ⟨-, -, rfl⟩ := EquationRules.placeRow_inj same
  rcases move with stepped | forward | backward
  · exact no_sortedStep_of_rewriteAt (outerAction_rewriteAt (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) stepped
  · exact no_contextStep (source := outerAction) (target := innerAction) (by decide +kernel) forward
  · exact no_contextStep (source := innerAction) (target := outerAction) (by decide +kernel) backward

/-! ## CCS with replication -/

/-- **CCS with replication read by the capture convention**: its canonical presentation, its equations without
declarations. -/
def ccsRepCapture : LanguageDef.Source := captureReading ccsRepCanonical

/-- **The compiled run of CCS with replication read by the capture convention is its sorted GSLT**, a corollary of the
checks (`CompiledGSLT.compile_correct`); its binders carry no display names, so it is its own canonical
presentation. -/
theorem ccsRep_capture_compiledGSLT : RunsAsSortedGSLT RelationEnv.empty ccsRepCapture ccsRepCapture procSort [] :=
  compile_correct (by decide +kernel) (by decide_cbv) (empty_rows _ _) (EquationRules.Controls.empty_dataRows _)

/-- **Negative: the authored exchange is the identity under the capture convention.** Its sides, `ν x0. ν x1. P` and
`ν x1. ν x0. P`, differ only in the display names of their binders; erased, they are one pattern, so read by the
capture convention the exchange relates a process only to itself. -/
theorem ccsRep_exchange_capture : ∀ e ∈ ccsRep.equations, e.name = "RestrictionExchange@0" →
    e.left ≠ e.right ∧ e.left.eraseBinderMetadata = e.right.eraseBinderMetadata := by
  decide_cbv

/-- **The exchange under its declaration exchanges the two names**: `ν x. ν y. {x.0, ~y.0}` is `ν x. ν y. {y.0, ~x.0}`,
the declaration giving `P` its two binders exchanged on the right. -/
theorem ccsRep_declared_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) ccsRepDeclaredCanonical [] procSort outerAction
      innerAction :=
  ⟨0, .declared (equation := ccsRepDeclaredCanonical.equations[1]'(by decide +kernel)) (orientation := .forward)
    (scope := orientationScope ccsRepDeclaredCanonical
      (ccsRepDeclaredCanonical.equations[1]'(by decide +kernel)) .forward procSort)
    (spec := TotalityControls.exchangeDeclaration) (bindings := [("P", cPar [cAct 1, cCoAct 0])])
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel)
    (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **Positive: the declared run exchanges the restricted names in one move**: the compiled run of CCS with replication,
its equations carrying the declarations of its core rows, moves from the row of `ν x. ν y. {x.0, ~y.0}` to the row of
`ν x. ν y. {y.0, ~x.0}`, by the exchange at the root. -/
theorem ccsRep_declared_exchanges : ∃ program, clausesOf ccsRepDeclaredCanonical [] = .ok program ∧
    Moves (premiseRelations RelationEnv.empty ccsRepDeclaredCanonical) program moves
      (placeRow [] procSort outerAction) (placeRow [] procSort innerAction) := by
  obtain ⟨program, computed, -, compiled⟩ := ccsRep_compiledGSLT
  have source : OpenPatternWellSorted ccsRepDeclaredCanonical FreeTypeContext.empty [] procSort outerAction :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have step :
      SortedEquationContextStep (engineBasePremises RelationEnv.empty) ccsRepDeclaredCanonical [] procSort
        outerAction innerAction :=
    .inContext .hole (.here source.1) (representationCompatible_apply "CNu" "CNu" _ _)
      (.inl ccsRep_declared_instance)
  exact ⟨program, computed, ((compiled nil_mem_collectionFreeContexts_empty).1 ⟨_, source⟩ _).mpr
    ⟨⟨innerAction, checkOpenPatternWellSorted_sound (by decide +kernel)⟩, rfl, .inr (.inl step)⟩⟩

/-- **Negative: under the capture convention every sorted equation instance from `ν x. ν y. {x.0, ~y.0}` is the
identity**, at every binder context and sort: the exchange is the one equation whose matched side matches it, and its
two sides are one pattern. -/
theorem ccsRep_capture_instances_identity {bound : List TypeExpr} {type : TypeExpr} {target : Pattern}
    (instance' :
      SortedEquationInstance (engineBasePremises RelationEnv.empty) ccsRepCapture bound type outerAction
        target) :
    target = outerAction := by
  have fixed : ∀ reduct ∈ instanceReducts ccsRepCapture outerAction, reduct = some outerAction := by
    decide +kernel
  exact Option.some.inj (fixed _ (reduct_mem_of_instance (by decide +kernel) instance'))


/-- **Negative: no move of the capture convention exchanges the restricted names.** No sorted step leaves
`ν x. ν y. {x.0, ~y.0}`, and no sorted equation step relates it to `ν x. ν y. {y.0, ~x.0}` in either direction
(`EquationStepBound.no_contextStep`); so the compiled run of the capture reading has no move from the first row
to the second, which the declared run makes (`ccsRep_declared_exchanges`). -/
theorem ccsRep_capture_no_exchange_move : ∃ program, clausesOf ccsRepCapture [] = .ok program ∧
    ¬ Moves (premiseRelations RelationEnv.empty ccsRepCapture) program moves (placeRow [] procSort outerAction)
      (placeRow [] procSort innerAction) := by
  obtain ⟨program, computed, -, compiled⟩ := ccsRep_capture_compiledGSLT
  refine ⟨program, computed, fun moved => ?_⟩
  obtain ⟨⟨target, _⟩, same, move⟩ := ((compiled nil_mem_collectionFreeContexts_empty).1
    ⟨outerAction, checkOpenPatternWellSorted_sound (by decide +kernel)⟩ _).mp moved
  obtain ⟨-, -, rfl⟩ := EquationRules.placeRow_inj same
  rcases move with stepped | forward | backward
  · exact no_sortedStep_of_rewriteAt (outerAction_rewriteAt (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) stepped
  · exact no_contextStep (source := outerAction) (target := innerAction) (by decide +kernel) forward
  · exact no_contextStep (source := innerAction) (target := outerAction) (by decide +kernel) backward

/-! ## CCS with recursion -/

/-- **CCS with recursion read by the capture convention**: its canonical presentation, its equations without
declarations. -/
def ccsRecCapture : LanguageDef.Source := captureReading ccsRecCanonical

/-- **The compiled run of CCS with recursion read by the capture convention is its sorted GSLT**, a corollary of the
checks (`CompiledGSLT.compile_correct`); its binders carry no display names, so it is its own canonical
presentation. -/
theorem ccsRec_capture_compiledGSLT : RunsAsSortedGSLT RelationEnv.empty ccsRecCapture ccsRecCapture procSort [] :=
  compile_correct (signatures := ccsRecSignatures) (by decide +kernel) (by decide_cbv)
    (fun _ member => absurd member List.not_mem_nil) (EquationRules.Controls.empty_dataRows _)

/-- **Negative: the authored exchange is the identity under the capture convention.** Its sides, `ν x0. ν x1. P` and
`ν x1. ν x0. P`, differ only in the display names of their binders; erased, they are one pattern, so read by the
capture convention the exchange relates a process only to itself. -/
theorem ccsRec_exchange_capture : ∀ e ∈ ccsRec.equations, e.name = "RestrictionExchange@0" →
    e.left ≠ e.right ∧ e.left.eraseBinderMetadata = e.right.eraseBinderMetadata := by
  decide_cbv

/-- **The exchange under its declaration exchanges the two names**: `ν x. ν y. {x.0, ~y.0}` is `ν x. ν y. {y.0, ~x.0}`,
the declaration giving `P` its two binders exchanged on the right. -/
theorem ccsRec_declared_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) ccsRecDeclaredCanonical [] procSort outerAction
      innerAction :=
  ⟨0, .declared (equation := ccsRecDeclaredCanonical.equations[1]'(by decide +kernel)) (orientation := .forward)
    (scope := orientationScope ccsRecDeclaredCanonical
      (ccsRecDeclaredCanonical.equations[1]'(by decide +kernel)) .forward procSort)
    (spec := TotalityControls.exchangeDeclaration) (bindings := [("P", cPar [cAct 1, cCoAct 0])])
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel)
    (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **Positive: the declared run exchanges the restricted names in one move**: the compiled run of CCS with recursion,
its equations carrying the declarations of its core rows, moves from the row of `ν x. ν y. {x.0, ~y.0}` to the row of
`ν x. ν y. {y.0, ~x.0}`, by the exchange at the root. -/
theorem ccsRec_declared_exchanges : ∃ program, clausesOf ccsRecDeclaredCanonical [] = .ok program ∧
    Moves (premiseRelations RelationEnv.empty ccsRecDeclaredCanonical) program moves
      (placeRow [] procSort outerAction) (placeRow [] procSort innerAction) := by
  obtain ⟨program, computed, -, compiled⟩ := ccsRec_compiledGSLT RelationEnv.empty
    (fun _ member => absurd member List.not_mem_nil) (EquationRules.Controls.empty_dataRows _)
  have source : OpenPatternWellSorted ccsRecDeclaredCanonical FreeTypeContext.empty [] procSort outerAction :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have step :
      SortedEquationContextStep (engineBasePremises RelationEnv.empty) ccsRecDeclaredCanonical [] procSort
        outerAction innerAction :=
    .inContext .hole (.here source.1) (representationCompatible_apply "CNu" "CNu" _ _)
      (.inl ccsRec_declared_instance)
  exact ⟨program, computed, ((compiled nil_mem_collectionFreeContexts_empty).1 ⟨_, source⟩ _).mpr
    ⟨⟨innerAction, checkOpenPatternWellSorted_sound (by decide +kernel)⟩, rfl, .inr (.inl step)⟩⟩

/-- **Negative: under the capture convention every sorted equation instance from `ν x. ν y. {x.0, ~y.0}` is the
identity**, at every binder context and sort: the exchange is the one equation whose matched side matches it, and its
two sides are one pattern. -/
theorem ccsRec_capture_instances_identity {bound : List TypeExpr} {type : TypeExpr} {target : Pattern}
    (instance' :
      SortedEquationInstance (engineBasePremises RelationEnv.empty) ccsRecCapture bound type outerAction
        target) :
    target = outerAction := by
  have fixed : ∀ reduct ∈ instanceReducts ccsRecCapture outerAction, reduct = some outerAction := by
    decide +kernel
  exact Option.some.inj (fixed _ (reduct_mem_of_instance (by decide +kernel) instance'))


/-- **Negative: no move of the capture convention exchanges the restricted names.** No sorted step leaves
`ν x. ν y. {x.0, ~y.0}`, and no sorted equation step relates it to `ν x. ν y. {y.0, ~x.0}` in either direction
(`EquationStepBound.no_contextStep`); so the compiled run of the capture reading has no move from the first row
to the second, which the declared run makes (`ccsRec_declared_exchanges`). -/
theorem ccsRec_capture_no_exchange_move : ∃ program, clausesOf ccsRecCapture [] = .ok program ∧
    ¬ Moves (premiseRelations RelationEnv.empty ccsRecCapture) program moves (placeRow [] procSort outerAction)
      (placeRow [] procSort innerAction) := by
  obtain ⟨program, computed, -, compiled⟩ := ccsRec_capture_compiledGSLT
  refine ⟨program, computed, fun moved => ?_⟩
  obtain ⟨⟨target, _⟩, same, move⟩ := ((compiled nil_mem_collectionFreeContexts_empty).1
    ⟨outerAction, checkOpenPatternWellSorted_sound (by decide +kernel)⟩ _).mp moved
  obtain ⟨-, -, rfl⟩ := EquationRules.placeRow_inj same
  rcases move with stepped | forward | backward
  · exact no_sortedStep_of_rewriteAt (outerAction_rewriteAt (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) stepped
  · exact no_contextStep (source := outerAction) (target := innerAction) (by decide +kernel) forward
  · exact no_contextStep (source := innerAction) (target := outerAction) (by decide +kernel) backward

/-! ## Mobile ambients with communication -/

/-- **Mobile ambients with communication read by the capture convention**: its canonical presentation, its equations
without declarations. -/
def ambientCommCapture : LanguageDef.Source := captureReading ambientCommCanonical

/-- **The compiled run of mobile ambients with communication read by the capture convention is its sorted GSLT**, a
corollary of the checks (`CompiledGSLT.compile_correct`); its binders carry no display names, so it is its own
canonical presentation. -/
theorem ambientComm_capture_compiledGSLT :
    RunsAsSortedGSLT RelationEnv.empty ambientCommCapture ambientCommCapture procSort [] :=
  compile_correct (by decide +kernel) (by decide_cbv) (empty_rows _ _) (EquationRules.Controls.empty_dataRows _)

/-- **Negative: the authored exchange is the identity under the capture convention.** Its sides, `ν x0. ν x1. P` and
`ν x1. ν x0. P`, differ only in the display names of their binders; erased, they are one pattern, so read by the
capture convention the exchange relates a process only to itself. -/
theorem ambientComm_exchange_capture : ∀ e ∈ ambientComm.equations, e.name = "RestrictionExchange@0" →
    e.left ≠ e.right ∧ e.left.eraseBinderMetadata = e.right.eraseBinderMetadata := by
  decide_cbv

/-- **The exchange under its declaration exchanges the two names**: `ν x. ν y. {open x. 0, y[0]}` is
`ν x. ν y. {open y. 0, x[0]}`, the declaration giving `P` its two binders exchanged on the right. -/
theorem ambientComm_declared_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical [] procSort outerOpening
      innerOpening :=
  ⟨0, .declared (equation := ambientCommDeclaredCanonical.equations[1]'(by decide +kernel)) (orientation := .forward)
    (scope := orientationScope ambientCommDeclaredCanonical
      (ambientCommDeclaredCanonical.equations[1]'(by decide +kernel)) .forward procSort)
    (spec := TotalityControls.exchangeDeclaration) (bindings := [("P", aPar [aOpen 1, aAmb 0])])
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel)
    (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **Positive: the declared run exchanges the restricted names in one move**: the compiled run of mobile ambients with
communication, its equations carrying the declarations of its core rows, moves from the row of
`ν x. ν y. {open x. 0, y[0]}` to the row of `ν x. ν y. {open y. 0, x[0]}`, by the exchange at the root. -/
theorem ambientComm_declared_exchanges : ∃ program, clausesOf ambientCommDeclaredCanonical [] = .ok program ∧
    Moves (premiseRelations RelationEnv.empty ambientCommDeclaredCanonical) program moves
      (placeRow [] procSort outerOpening) (placeRow [] procSort innerOpening) := by
  obtain ⟨program, computed, -, compiled⟩ := ambientComm_compiledGSLT
  have source : OpenPatternWellSorted ambientCommDeclaredCanonical FreeTypeContext.empty [] procSort outerOpening :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have step :
      SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical [] procSort
        outerOpening innerOpening :=
    .inContext .hole (.here source.1) (representationCompatible_apply "ANu" "ANu" _ _)
      (.inl ambientComm_declared_instance)
  exact ⟨program, computed, ((compiled nil_mem_collectionFreeContexts_empty).1 ⟨_, source⟩ _).mpr
    ⟨⟨innerOpening, checkOpenPatternWellSorted_sound (by decide +kernel)⟩, rfl, .inr (.inl step)⟩⟩

/-- `ε : ν x. ν y. {open x. 0, y[0]}`: `outerOpening` under the empty capability path. -/
def emptyPathOpening : Pattern := .apply "ACap" [.apply "CapEps" [], outerOpening]

/-- **Negative: under the capture convention every sorted equation instance from `ν x. ν y. {open x. 0, y[0]}` is the
term itself or `ε : ν x. ν y. {open x. 0, y[0]}`**, at every binder context and sort: the exchange, whose two sides are
one pattern, relates it only to itself, and the law of the empty capability path, `ε : P = P`, read backwards matches
every process; no other side of an equation matches it. -/
theorem ambientComm_capture_instances_identity {bound : List TypeExpr} {type : TypeExpr} {target : Pattern}
    (instance' :
      SortedEquationInstance (engineBasePremises RelationEnv.empty) ambientCommCapture bound type outerOpening
        target) :
    target = outerOpening ∨ target = emptyPathOpening := by
  have reducts : ∀ reduct ∈ instanceReducts ambientCommCapture outerOpening,
      reduct = some outerOpening ∨ reduct = some emptyPathOpening := by
    decide +kernel
  rcases reducts _ (reduct_mem_of_instance (by decide +kernel) instance') with same | same
  · exact .inl (Option.some.inj same)
  · exact .inr (Option.some.inj same)


/-- **Negative: no move of the capture convention exchanges the restricted names.** No sorted step leaves
`ν x. ν y. {open x. 0, y[0]}`, and no sorted equation step relates it to `ν x. ν y. {open y. 0, x[0]}` in either
direction (`EquationStepBound.no_contextStep`); so the compiled run of the capture reading has no move from the
first row to the second, which the declared run makes (`ambientComm_declared_exchanges`). -/
theorem ambientComm_capture_no_exchange_move : ∃ program, clausesOf ambientCommCapture [] = .ok program ∧
    ¬ Moves (premiseRelations RelationEnv.empty ambientCommCapture) program moves (placeRow [] procSort outerOpening)
      (placeRow [] procSort innerOpening) := by
  obtain ⟨program, computed, -, compiled⟩ := ambientComm_capture_compiledGSLT
  refine ⟨program, computed, fun moved => ?_⟩
  obtain ⟨⟨target, _⟩, same, move⟩ := ((compiled nil_mem_collectionFreeContexts_empty).1
    ⟨outerOpening, checkOpenPatternWellSorted_sound (by decide +kernel)⟩ _).mp moved
  obtain ⟨-, -, rfl⟩ := EquationRules.placeRow_inj same
  rcases move with stepped | forward | backward
  · exact no_sortedStep_of_rewriteAt (outerOpening_rewriteAt (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) stepped
  · exact no_contextStep (source := outerOpening) (target := innerOpening) (by decide +kernel) forward
  · exact no_contextStep (source := innerOpening) (target := outerOpening) (by decide +kernel) backward

/-! ## Mobile ambients with restriction -/

/-- **Mobile ambients with restriction read by the capture convention**: its canonical presentation, its equations
without declarations. -/
def ambientNuCapture : LanguageDef.Source := captureReading ambientNuCanonical

/-- **The compiled run of mobile ambients with restriction read by the capture convention is its sorted GSLT**, a
corollary of the checks (`CompiledGSLT.compile_correct`); its binders carry no display names, so it is its own
canonical presentation. -/
theorem ambientNu_capture_compiledGSLT : RunsAsSortedGSLT RelationEnv.empty ambientNuCapture ambientNuCapture procSort [] :=
  compile_correct (by decide +kernel) (by decide_cbv) (empty_rows _ _) (EquationRules.Controls.empty_dataRows _)

/-- **Negative: the authored exchange is the identity under the capture convention.** Its sides, `ν x0. ν x1. P` and
`ν x1. ν x0. P`, differ only in the display names of their binders; erased, they are one pattern, so read by the
capture convention the exchange relates a process only to itself. -/
theorem ambientNu_exchange_capture : ∀ e ∈ ambientNu.equations, e.name = "RestrictionExchange@0" →
    e.left ≠ e.right ∧ e.left.eraseBinderMetadata = e.right.eraseBinderMetadata := by
  decide_cbv

/-- **The exchange under its declaration exchanges the two names**: `ν x. ν y. {open x. 0, y[0]}` is
`ν x. ν y. {open y. 0, x[0]}`, the declaration giving `P` its two binders exchanged on the right. -/
theorem ambientNu_declared_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical [] procSort outerOpening
      innerOpening :=
  ⟨0, .declared (equation := ambientNuDeclaredCanonical.equations[1]'(by decide +kernel)) (orientation := .forward)
    (scope := orientationScope ambientNuDeclaredCanonical
      (ambientNuDeclaredCanonical.equations[1]'(by decide +kernel)) .forward procSort)
    (spec := TotalityControls.exchangeDeclaration) (bindings := [("P", aPar [aOpen 1, aAmb 0])])
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel)
    (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **Positive: the declared run exchanges the restricted names in one move**: the compiled run of mobile ambients with
restriction, its equations carrying the declarations of its core rows, moves from the row of
`ν x. ν y. {open x. 0, y[0]}` to the row of `ν x. ν y. {open y. 0, x[0]}`, by the exchange at the root. -/
theorem ambientNu_declared_exchanges : ∃ program, clausesOf ambientNuDeclaredCanonical [] = .ok program ∧
    Moves (premiseRelations RelationEnv.empty ambientNuDeclaredCanonical) program moves
      (placeRow [] procSort outerOpening) (placeRow [] procSort innerOpening) := by
  obtain ⟨program, computed, -, compiled⟩ := ambientNu_compiledGSLT
  have source : OpenPatternWellSorted ambientNuDeclaredCanonical FreeTypeContext.empty [] procSort outerOpening :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have step :
      SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical [] procSort
        outerOpening innerOpening :=
    .inContext .hole (.here source.1) (representationCompatible_apply "ANu" "ANu" _ _)
      (.inl ambientNu_declared_instance)
  exact ⟨program, computed, ((compiled nil_mem_collectionFreeContexts_empty).1 ⟨_, source⟩ _).mpr
    ⟨⟨innerOpening, checkOpenPatternWellSorted_sound (by decide +kernel)⟩, rfl, .inr (.inl step)⟩⟩

/-- **Negative: under the capture convention every sorted equation instance from `ν x. ν y. {open x. 0, y[0]}` is the
identity**, at every binder context and sort: the exchange is the one equation whose matched side matches it, and its
two sides are one pattern. -/
theorem ambientNu_capture_instances_identity {bound : List TypeExpr} {type : TypeExpr} {target : Pattern}
    (instance' :
      SortedEquationInstance (engineBasePremises RelationEnv.empty) ambientNuCapture bound type outerOpening
        target) :
    target = outerOpening := by
  have fixed : ∀ reduct ∈ instanceReducts ambientNuCapture outerOpening, reduct = some outerOpening := by
    decide +kernel
  exact Option.some.inj (fixed _ (reduct_mem_of_instance (by decide +kernel) instance'))


/-- **Negative: no move of the capture convention exchanges the restricted names.** No sorted step leaves
`ν x. ν y. {open x. 0, y[0]}`, and no sorted equation step relates it to `ν x. ν y. {open y. 0, x[0]}` in either
direction (`EquationStepBound.no_contextStep`); so the compiled run of the capture reading has no move from the
first row to the second, which the declared run makes (`ambientNu_declared_exchanges`). -/
theorem ambientNu_capture_no_exchange_move : ∃ program, clausesOf ambientNuCapture [] = .ok program ∧
    ¬ Moves (premiseRelations RelationEnv.empty ambientNuCapture) program moves (placeRow [] procSort outerOpening)
      (placeRow [] procSort innerOpening) := by
  obtain ⟨program, computed, -, compiled⟩ := ambientNu_capture_compiledGSLT
  refine ⟨program, computed, fun moved => ?_⟩
  obtain ⟨⟨target, _⟩, same, move⟩ := ((compiled nil_mem_collectionFreeContexts_empty).1
    ⟨outerOpening, checkOpenPatternWellSorted_sound (by decide +kernel)⟩ _).mp moved
  obtain ⟨-, -, rfl⟩ := EquationRules.placeRow_inj same
  rcases move with stepped | forward | backward
  · exact no_sortedStep_of_rewriteAt (outerOpening_rewriteAt (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) stepped
  · exact no_contextStep (source := outerOpening) (target := innerOpening) (by decide +kernel) forward
  · exact no_contextStep (source := innerOpening) (target := outerOpening) (by decide +kernel) backward

end Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.rho_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.channelPlace_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.quoteDrop_communicates
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.apartExchange_no_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.rho_untyped_at_nameBags
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.dropBag_excluded
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.step_iff_of_rewrites
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.binderBody_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccsCore_canonical
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccsDeclaredCanonical_declarations
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccs_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccs_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccs_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.extrusion_reacts
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.apartGuards_no_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientCommCore_canonical
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientCommDeclaredCanonical_declarations
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_extrusion_opens
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_apartOpen_no_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNuCore_canonical
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNuDeclaredCanonical_declarations
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_extrusion_opens
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_apartOpen_no_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS.ccsRepCore_canonical
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS.ccsRepDeclaredCanonical_declarations
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS.ccsRep_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS.ccsRep_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS.ccsRecCore_canonical
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS.ccsRecDeclaredCanonical_declarations
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS.ccsRec_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS.ccsRec_compiledGSLT
#print axioms Mettapedia.GSLT.LanguageDef.EquationStepBound.oneReplacement_fill
#print axioms Mettapedia.GSLT.LanguageDef.EquationStepBound.lawBound_of_derived
#print axioms Mettapedia.GSLT.LanguageDef.EquationStepBound.rootBound_of_generator
#print axioms Mettapedia.GSLT.LanguageDef.EquationStepBound.stepBound_of_contextStep
#print axioms Mettapedia.GSLT.LanguageDef.EquationStepBound.no_contextStep
#print axioms Mettapedia.GSLT.LanguageDef.EquationStepBound.reduct_mem_of_instance
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.outerAction_rewriteAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.outerOpening_rewriteAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccs_capture_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccs_exchange_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccs_declared_instance
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccs_declared_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccs_capture_instances_identity
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccs_capture_no_exchange_move
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRep_capture_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRep_exchange_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRep_declared_instance
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRep_declared_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRep_capture_instances_identity
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRep_capture_no_exchange_move
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRec_capture_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRec_exchange_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRec_declared_instance
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRec_declared_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRec_capture_instances_identity
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ccsRec_capture_no_exchange_move
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientComm_capture_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientComm_exchange_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientComm_declared_instance
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientComm_declared_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientComm_capture_instances_identity
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientComm_capture_no_exchange_move
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientNu_capture_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientNu_exchange_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientNu_declared_instance
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientNu_declared_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientNu_capture_instances_identity
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredCalculiControls.ambientNu_capture_no_exchange_move
