module

public import Mettapedia.GSLT.Compilation.Hosting.Index
public import Mettapedia.GSLT.Compilation.ModuleProgramControls

/-!
# Controls of the flat root entry on the sorted source

`Index.FlatRootEntry.sorted` assumes five things of one presentation: the uniform compiler accepts it
(`ModuleProgram.compileAt`), it is equation-free, the external rows are sorted, the context has no variable of a
collection type, and the root compiler accepts it.

* **Positive** (`retry_hypotheses`, `retry_fires`). The retry process, read from its source file, meets all five at the
  empty relation environment and the empty context. At the instance of the field, `Retry` is hosted by the state of its
  row, and the move from `Retry` to `Arrived` is one firing from that state, to a state that reads as the row of
  `Arrived`.
* **Negative** (`pool_hypotheses`, `pool_not_hosted`). The same rule beside a constructor with a bag of states meets
  the other four and is not equation-free: the root compiler refuses equations and collection algebras, not bags, so
  its acceptance does not give equation-freeness. There the conclusion fails, and so does every weak correspondence
  with its relation (`pool_not_weak`): the bag `{Retry}` moves to itself by the identity permutation of its members
  (`pool_moves`), and no firing of the root program starts at its row (`pool_stuck`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.SortedControls

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.Match (applyBindings Pattern.isMatchCorrect)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises step_of_instance sides_of_step)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext OpenPatternWellSorted CollectionTypedAt)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationContextStep)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts
  nil_mem_collectionFreeContexts_empty)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open RuleSyntax.Presentation.Schematic (Tm)
open RuleSyntax.Machines (stepSystem ReadsBag rootRules rowState rowState_reads)
open Mettapedia.GSLT.Compilation.Uniform
open TypedEquations (ObjectMove)
open RootRewritesOnTheStep (encode)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-- The sort of the controls. -/
abbrev stateSort : TypeExpr := .base "State"

private theorem ok_get {ε α : Type} : ∀ (result : Except ε α) (isSome : result.toOption.isSome = true),
    result = .ok (result.toOption.get isSome)
  | .ok _, _ => rfl
  | .error _, isSome => by simp [Except.toOption] at isSome

/-! ## Positive: the retry process from its source file -/

/-- **The presentation the uniform compiler reads from the retry module**: the five rows of the retry process, under
the qualified name of its theory (`ModuleProgramControls.source_is_five_rows`). -/
def machine : LanguageDef.Source := {FiniteInference.RetryProcess.language with name := "RetryProcess.Machine"}

/-- **The output of the uniform compiler on the retry module.** -/
def output : ModuleProgram.Output stateSort :=
  ModuleProgramControls.program.toOption.get (by
    have accepted := ModuleProgramControls.admitted
    revert accepted
    generalize ModuleProgramControls.program = result
    cases result <;> simp [Except.toOption, Except.isOk, Except.toBool])

theorem emitted :
    ModuleProgram.compileAt ModuleProgramControls.RetryProcess.library ModuleProgramControls.RetryProcess.module
      stateSort [] = .ok output :=
  ok_get _ _

theorem output_language : output.entry.language = machine := by
  obtain ⟨reading, -, -⟩ := (ModuleProgram.compileAt_iff ..).mp emitted
  obtain ⟨total, -, -⟩ := (ModuleProgram.read_iff ..).mp reading
  have actual := ModuleProgramControls.source_is_five_rows
  change ((Mettapedia.GSLT.LanguageDef.ModuleSource.elaborateWithLogic ModuleProgramControls.RetryProcess.library
    ModuleProgramControls.RetryProcess.module).map Sigma.fst).toOption = _ at actual
  rw [total] at actual
  exact Option.some.inj actual

theorem output_canonical : output.entry.language.eraseBinderMetadata = machine := by
  rw [output_language]
  rfl

/-- The schemas of the root compiler on the retry machine. -/
def schemas : List (Tm × Tm) :=
  match RootRewritesOnTheStep.compile machine with
  | .ok schemas => schemas
  | .error _ => []

theorem machine_root : RootRewritesOnTheStep.compile machine = .ok schemas := by
  have accepted : (RootRewritesOnTheStep.compile machine).isOk = true := by decide +kernel
  unfold schemas
  cases compiled : RootRewritesOnTheStep.compile machine with
  | ok _ => rfl
  | error _ => rw [compiled] at accepted; cases accepted

theorem free : output.entry.language.eraseBinderMetadata.isEquationFree = true := by
  rw [output_canonical]
  decide +kernel

theorem rows : output.entry.SortedRows RelationEnv.empty := fun _ member => absurd member List.not_mem_nil

theorem root : RootRewritesOnTheStep.compile output.entry.language.eraseBinderMetadata = .ok schemas := by
  rw [output_canonical]
  exact machine_root

/-- **The five hypotheses of the `sorted` field hold together** at the retry module, the empty relation environment
and the empty context. -/
theorem retry_hypotheses :
    ModuleProgram.compileAt ModuleProgramControls.RetryProcess.library ModuleProgramControls.RetryProcess.module
        stateSort [] = .ok output ∧
      output.entry.language.eraseBinderMetadata.isEquationFree = true ∧
      output.entry.SortedRows RelationEnv.empty ∧
      ([] : List TypeExpr) ∈ collectionFreeContexts FreeTypeContext.empty ∧
      RootRewritesOnTheStep.compile output.entry.language.eraseBinderMetadata = .ok schemas :=
  ⟨emitted, free, rows, nil_mem_collectionFreeContexts_empty, root⟩

/-- An object term of the output at a nullary constructor of the retry machine. -/
def object (label : String) (named : label ∈ ["Retry", "Arrived", "Trap"]) :
    ObjectTerm output.entry.language.eraseBinderMetadata [] stateSort :=
  ⟨.apply label [], by
    have checked : ∀ label ∈ ["Retry", "Arrived", "Trap"],
        Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkSchemaHasType machine FreeTypeContext.empty []
          (.apply label []) stateSort = true := by
      decide +kernel
    have typed :=
      (Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkSchemaHasType_sound (checked label named)).forget
    rw [output_canonical]
    exact ⟨typed, rfl, rfl, typed.isWellScopedAt⟩⟩

/-- `Retry`, as an object term of the output. -/
def retry : ObjectTerm output.entry.language.eraseBinderMetadata [] stateSort := object "Retry" (by simp)

/-- `Arrived`, as an object term of the output. -/
def arrived : ObjectTerm output.entry.language.eraseBinderMetadata [] stateSort := object "Arrived" (by simp)

/-- The authored row `RetryToArrived` of the retry machine is a step of the engine. -/
theorem machine_step :
    Step (engineBasePremises RelationEnv.empty) machine (.apply "Retry" []) (.apply "Arrived" []) := by
  have member : machine.rewrites[1]'(by decide +kernel) ∈ machine.rewrites := List.getElem_mem _
  have stepped := step_of_instance (relEnv := RelationEnv.empty) (RootRewritesOnTheStep.compile_plain machine_root)
    member (by decide +kernel) (by decide +kernel) (by decide +kernel) []
  have left : applyBindings [] (machine.rewrites[1]'(by decide +kernel)).left = .apply "Retry" [] := by
    decide +kernel
  have right : applyBindings [] (machine.rewrites[1]'(by decide +kernel)).right = .apply "Arrived" [] := by
    decide +kernel
  rw [left, right] at stepped
  exact stepped

/-- **The move from `Retry` to `Arrived`**, in the sorted GSLT of the output. -/
theorem retry_moves :
    ObjectMove RelationEnv.empty output.entry.language.eraseBinderMetadata [] stateSort retry arrived := by
  refine (SourceSemantics.objectMove_iff_step emitted free RelationEnv.empty rows
    nil_mem_collectionFreeContexts_empty retry arrived).mpr ?_
  change Step _ _ (.apply "Retry" []) (.apply "Arrived" [])
  rw [output_canonical]
  exact machine_step

/-- **An instance of the `sorted` field, with one source move and its firing.** At the retry module the field gives a
strict weak correspondence; `Retry` is related to the state of its row; the move from `Retry` to `Arrived` is one step
of the root program at one frame from that state, to a state that is related to `Arrived`, shows it, and reads as its
row. -/
theorem retry_fires :
    ∃ C : WeakCorrespondence
        (equalityGSLT (ObjectTerm output.entry.language.eraseBinderMetadata [] stateSort)
          (ObjectMove RelationEnv.empty output.entry.language.eraseBinderMetadata [] stateSort))
        (stepSystem ℕ (rootRules schemas)),
      Strict C ∧ C.related retry (rowState (encode retry.1)) ∧
        ∃ next, (stepSystem ℕ (rootRules schemas)).Step (rowState (encode retry.1)) next ∧
          C.related arrived next ∧ C.shows arrived next ∧ ReadsBag next {encode arrived.1} := by
  obtain ⟨C, strict, related⟩ :=
    Index.flatRoot.sorted emitted free RelationEnv.empty rows nil_mem_collectionFreeContexts_empty root
  have start : C.related retry (rowState (encode retry.1)) := (related _ _).mpr (rowState_reads _)
  obtain ⟨next, stepped, related', shown⟩ := strict.forward_one start retry_moves
  exact ⟨C, strict, start, next, stepped, related', shown, (related _ _).mp related'⟩

/-! ## Negative: a bag beside the rule -/

open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL in
Module PoolBeside {
  Theory Machine() {
    Types { State; }
    Terms {
      Retry . |- "retry" : State;
      Arrived . |- "arrived" : State;
      Pool . members:HashBag(State) |- "{" members.*sep(",") "}" : State;
    }
    Rewrites {
      RetryToArrived : "Retry" ~> "Arrived";
    }
  }
  theory Machine()
}

/-- **The output of the uniform compiler on the module with the bag.** -/
def poolOutput : ModuleProgram.Output stateSort :=
  (ModuleProgram.compileAt [] PoolBeside.module stateSort []).toOption.get (by decide +kernel)

theorem pool_emitted : ModuleProgram.compileAt [] PoolBeside.module stateSort [] = .ok poolOutput :=
  ok_get _ _

/-- The presentation the field reads from the module with the bag. -/
abbrev poolLanguage : LanguageDef.Source := poolOutput.entry.language.eraseBinderMetadata

/-- The schemas of the root compiler on it. -/
def poolSchemas : List (Tm × Tm) :=
  match RootRewritesOnTheStep.compile poolLanguage with
  | .ok schemas => schemas
  | .error _ => []

/-- `{Retry}`, the bag of one `Retry`. The one parameter of `Pool` is a bag, so the terms of `Pool` are the bags
themselves. -/
def poolBag : Pattern := .collection .hashBag [.apply "Retry" []] none

/-- What the kernel computes of the presentation, in one evaluation of the compiler. -/
private theorem pool_checks :
    poolLanguage.isEquationFree = false ∧ (RootRewritesOnTheStep.compile poolLanguage).isOk = true ∧
      Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkSchemaHasType poolLanguage FreeTypeContext.empty []
        poolBag stateSort = true ∧
      Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkSchemaHasType poolLanguage FreeTypeContext.empty []
        poolBag (.collection .hashBag stateSort) = true ∧
      poolLanguage.terms.any (fun rule => rule.params.any fun parameter =>
        decide (parameter.typeExpr = .collection .hashBag stateSort)) = true ∧
      poolLanguage.rewrites.all (fun rule =>
        Pattern.isMatchCorrect rule.left && decide (rule.left = .apply "Retry" [])) = true := by
  decide +kernel

theorem pool_root : RootRewritesOnTheStep.compile poolLanguage = .ok poolSchemas := by
  have accepted := pool_checks.2.1
  unfold poolSchemas
  cases compiled : RootRewritesOnTheStep.compile poolLanguage with
  | ok _ => rfl
  | error _ => rw [compiled] at accepted; cases accepted

/-- **Exactly one hypothesis fails.** The uniform compiler accepts the module, the rows of the empty environment are
sorted, the empty context has no variable of a collection type, and the root compiler accepts the presentation; the
presentation is not equation-free, since a constructor declares a bag. -/
theorem pool_hypotheses :
    ModuleProgram.compileAt [] PoolBeside.module stateSort [] = .ok poolOutput ∧
      poolLanguage.isEquationFree = false ∧ poolOutput.entry.SortedRows RelationEnv.empty ∧
      ([] : List TypeExpr) ∈ collectionFreeContexts FreeTypeContext.empty ∧
      RootRewritesOnTheStep.compile poolLanguage = .ok poolSchemas :=
  ⟨pool_emitted, pool_checks.1, fun _ member => absurd member List.not_mem_nil,
    nil_mem_collectionFreeContexts_empty, pool_root⟩

/-- `{Retry}`, as an object term of sort `State`. -/
def poolObject : ObjectTerm poolLanguage [] stateSort :=
  ⟨poolBag, by
    have typed :=
      (Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkSchemaHasType_sound pool_checks.2.2.1).forget
    exact ⟨typed, by decide +kernel, by decide +kernel, typed.isWellScopedAt⟩⟩

/-- A declaration of the presentation types the bag of one `Retry` as a bag. -/
theorem pool_collection :
    ∃ rule ∈ poolLanguage.terms, CollectionTypedAt poolLanguage rule .hashBag [.apply "Retry" []] := by
  obtain ⟨rule, member, carries⟩ := List.any_eq_true.mp pool_checks.2.2.2.2.1
  obtain ⟨parameter, parameterMember, isBag⟩ := List.any_eq_true.mp carries
  have typeIs : parameter.typeExpr = .collection .hashBag stateSort := of_decide_eq_true isBag
  refine ⟨rule, member, ?_⟩
  unfold CollectionTypedAt
  refine ⟨parameter, parameterMember, stateSort, ?_, FreeTypeContext.empty, [],
    (Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkSchemaHasType_sound pool_checks.2.2.2.1).forget⟩
  rw [typeIs]
  exact .here

/-- **`{Retry}` moves to itself** in the sorted GSLT: a permutation of the members of a bag, here the identity, is a
step of its equations at the root, and every such step is a move. -/
theorem pool_moves : ObjectMove RelationEnv.empty poolLanguage [] stateSort poolObject poolObject := by
  obtain ⟨_, member, carried⟩ := pool_collection
  have permuted : SortedEquationContextStep (engineBasePremises RelationEnv.empty) poolLanguage [] stateSort
      poolObject.1 poolObject.1 :=
    .inContext .hole (.here poolObject.2.1) (fun _ _ kept => kept)
      (Or.inr (.bagPerm member carried (List.Perm.refl _)))
  exact Or.inr (Or.inl permuted)

/-- **No firing starts at the row of `{Retry}`**: the only rule of the root program, `Retry ~> Arrived`, fires at no
row but `Retry`. -/
theorem pool_stuck :
    ∀ next, ¬ (stepSystem ℕ (rootRules poolSchemas)).Step (rowState (encode poolObject.1)) next := by
  intro _ fired
  have hosted : (FlatRoot.stepWeak RelationEnv.empty pool_root).related poolObject.1
      (rowState (encode poolObject.1)) :=
    (FlatRoot.stepWeak_related_iff pool_root).mpr (rowState_reads _)
  obtain ⟨_, stepped, -⟩ := FlatRoot.firing_observed pool_root hosted fired
  have lefts : ∀ rule ∈ poolLanguage.rewrites,
      Pattern.isMatchCorrect rule.left = true ∧ rule.left = .apply "Retry" [] := by
    intro rule member
    simpa using List.all_eq_true.mp pool_checks.2.2.2.2.2 rule member
  obtain ⟨rule, member, _, sourceIs, -⟩ :=
    sides_of_step (RootRewritesOnTheStep.compile_plain pool_root) (fun rule member => (lefts rule member).1) stepped
  rw [(lefts rule member).2] at sourceIs
  change Pattern.collection .hashBag [.apply "Retry" []] none = _ at sourceIs
  simp at sourceIs

/-- **Equation-freeness is needed, even for a weak hosting.** At the module with the bag, no weak correspondence,
strict or not, relates every object term to the states that read as its row: the move of `{Retry}` to itself must be
answered by a firing after silent steps from the state of its row, and no firing starts there (`pool_stuck`). -/
theorem pool_not_weak :
    ¬ ∃ C : WeakCorrespondence
        (equalityGSLT (ObjectTerm poolLanguage [] stateSort) (ObjectMove RelationEnv.empty poolLanguage [] stateSort))
        (stepSystem ℕ (rootRules poolSchemas)),
      ∀ s state, C.related s state ↔ ReadsBag state {encode s.1} := by
  rintro ⟨C, related⟩
  have start : C.related poolObject (rowState (encode poolObject.1)) := (related _ _).mpr (rowState_reads _)
  obtain ⟨_, _, silent, fired, -, -⟩ := C.forward start pool_moves
  rcases silent.cases_head with same | ⟨_, first, -⟩
  · subst same
    exact pool_stuck _ fired
  · exact pool_stuck _ first.1

/-- **The conclusion of the `sorted` field fails** at the module with the bag, where the other four hypotheses hold
(`pool_hypotheses`). -/
theorem pool_not_hosted :
    ¬ ∃ C : WeakCorrespondence
        (equalityGSLT (ObjectTerm poolLanguage [] stateSort) (ObjectMove RelationEnv.empty poolLanguage [] stateSort))
        (stepSystem ℕ (rootRules poolSchemas)),
      Strict C ∧ ∀ s state, C.related s state ↔ ReadsBag state {encode s.1} :=
  fun ⟨C, _, related⟩ => pool_not_weak ⟨C, related⟩

#print axioms emitted
#print axioms output_language
#print axioms machine_root
#print axioms retry_hypotheses
#print axioms machine_step
#print axioms retry_moves
#print axioms retry_fires
#print axioms pool_hypotheses
#print axioms pool_moves
#print axioms pool_stuck
#print axioms pool_not_weak
#print axioms pool_not_hosted

end Mettapedia.GSLT.Compilation.Hosting.SortedControls
