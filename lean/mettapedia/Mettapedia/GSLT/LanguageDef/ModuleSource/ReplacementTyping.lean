module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
public import Mettapedia.GSLT.LanguageDef.WellSortedFillInversion
public import Mathlib.Data.List.Perm.Subperm

/-!
# Typed argument transport for actual module replacements

Every replacement elaborates through `SignatureInterpretation.ReplacementPlan`
(backed by `OSLF.Binding.DerivedSigMor`). The proofs below connect a verified
`ReplacementPlan` and its action `InterpretationAgreement.planArgAction` to
well-sorted argument spines, occurrence permutations, and unit-reference
transport.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource

open Mettapedia.OSLF.MeTTaIL.Syntax WellSorted
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement

theorem compatibleParameter_type {old new : TermParam}
    (checked : compatibleParameter? old new = true) : parameterType? old = parameterType? new := by
  unfold compatibleParameter? at checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  exact checked.2

theorem compatibleParameter_representation {old new : TermParam}
    (checked : compatibleParameter? old new = true) (argument : Pattern) :
    MatchesParameterRepresentation old argument ↔ MatchesParameterRepresentation new argument := by
  cases old <;> cases new <;> first
    | rfl
    | simp_all [compatibleParameter?, matchesParameterRepresentation_abstractionNamed_iff,
        matchesParameterRepresentation_multiAbstractionNamed_iff]

theorem paramSlots_getElem :
    ∀ {ps : List TermParam} {ss : List ValueSort} (ok : paramSlots ps = some ss)
      (i : Nat) (h : i < ss.length),
      paramSort? (ps[i]'(paramSlots_length ok ▸ h)) = some ss[i]
  | [], [], _, _, h => nomatch h
  | p :: ps, ss, ok, i, h => by
      simp only [paramSlots, List.mapM_cons, bind, Option.bind, pure] at ok
      cases hp : paramSort? p with
      | none => rw [hp] at ok; cases ok
      | some s =>
          rw [hp] at ok
          cases hps : ps.mapM paramSort? with
          | none => rw [hps] at ok; cases ok
          | some tail =>
              rw [hps] at ok
              cases ok
              cases i with
              | zero => exact hp
              | succ k => exact paramSlots_getElem hps k (Nat.lt_of_succ_lt_succ h)

theorem checkReplacementTyping_category {old new : GrammarRule}
    (checked : checkReplacementTyping old new = true) : old.category = new.category := by
  unfold checkReplacementTyping at checked
  cases h : buildReplacementPlan old new with
  | none => simp [h] at checked
  | some plan => exact plan.category_eq

theorem plan_named_compatible {old new : GrammarRule} (plan : ReplacementPlan old new)
    (named : namedArguments? old new = true) :
    usesBareCollection? old = usesBareCollection? new ∧
      ∀ parameter ∈ new.params, ∃ previous,
        old.params[(old.params.map paramName).idxOf (paramName parameter)]? = some previous ∧
          compatibleParameter? previous parameter = true := by
  cases plan with
  | pack _ _ _ _ hNotNamed _ _ _ =>
      exact absurd (named.symm.trans hNotNamed) (by decide)
  | permute oldSlots newSlots hOld hNew _ _ hBare positions hLen hPos hSorts =>
      refine ⟨hBare, ?_⟩
      intro parameter member
      obtain ⟨j, hjLt, rfl⟩ := List.getElem_of_mem member
      have hjNew : j < newSlots.length := (paramSlots_length hNew).symm ▸ hjLt
      have hPosLt : j < positions.length := hLen.symm ▸ hjNew
      have hIdx : (positions.get ⟨j, hPosLt⟩).val =
          (old.params.map paramName).idxOf (paramName new.params[j]) := by
        have hGet := congrArg (fun l => l[j]?) hPos
        simp only [List.getElem?_map, List.getElem?_eq_getElem hPosLt,
          List.getElem?_eq_getElem hjLt, Option.map_some, Option.some.injEq] at hGet
        exact hGet
      have hOldIdxLt : (positions.get ⟨j, hPosLt⟩).val < old.params.length :=
        (paramSlots_length hOld) ▸ (positions.get ⟨j, hPosLt⟩).isLt
      have hAt : old.params[(old.params.map paramName).idxOf (paramName new.params[j])]? =
          some old.params[(positions.get ⟨j, hPosLt⟩).val] := by
        rw [← hIdx, List.getElem?_eq_getElem hOldIdxLt]
      refine ⟨old.params[(positions.get ⟨j, hPosLt⟩).val], hAt, ?_⟩
      have hOldSort := paramSlots_getElem hOld (positions.get ⟨j, hPosLt⟩).val (positions.get ⟨j, hPosLt⟩).isLt
      have hNewSort := paramSlots_getElem hNew j hjNew
      have hEqSort : oldSlots[(positions.get ⟨j, hPosLt⟩).val]'(positions.get ⟨j, hPosLt⟩).isLt = newSlots[j] :=
        hSorts ⟨j, hjNew⟩
      rw [hEqSort] at hOldSort
      exact (paramSort_eq_iff_compatible _ _).mp ⟨newSlots[j], hOldSort, hNewSort⟩

theorem checkReplacementTyping_named {old new : GrammarRule}
    (checked : checkReplacementTyping old new = true) (named : namedArguments? old new = true) :
    usesBareCollection? old = usesBareCollection? new ∧
      ∀ parameter ∈ new.params, ∃ previous,
        old.params[(old.params.map paramName).idxOf (paramName parameter)]? = some previous ∧
          compatibleParameter? previous parameter = true := by
  unfold checkReplacementTyping at checked
  cases h : buildReplacementPlan old new with
  | none => simp [h] at checked
  | some plan => exact plan_named_compatible plan named

theorem namedArguments_parameter_occurrences {old new : GrammarRule}
    (named : namedArguments? old new = true) :
    (new.params.map paramName).Perm (old.params.map paramName) := by
  simp only [namedArguments?, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at named
  have subset : new.params.map paramName ⊆ old.params.map paramName := by
    intro name member
    exact List.contains_iff_mem.mp (List.all_eq_true.mp named.1.2 name member)
  exact (List.subperm_of_subset named.2 subset).perm_of_length_le (Nat.le_of_eq named.1.1.symm)

theorem planArgAction_named_eq {old new : GrammarRule} (plan : ReplacementPlan old new)
    (named : namedArguments? old new = true) (arguments : List Pattern)
    (arity : arguments.length = old.params.length) (fallback : String → Pattern) :
    planArgAction plan arguments =
      (new.params.map paramName).map fun name =>
        (arguments[(old.params.map paramName).idxOf name]?).getD (fallback name) := by
  cases plan with
  | pack _ _ _ _ hNotNamed _ _ _ =>
      exact absurd (named.symm.trans hNotNamed) (by decide)
  | permute oldSlots newSlots hOld hNew _ _ _ positions hLen hPos _ =>
      simp only [planArgAction]
      apply List.ext_getElem
      · simp only [List.length_map, hLen, paramSlots_length hNew]
      · intro j hj1 hj2
        have hjPos : j < positions.length := by simpa using hj1
        have hjNew : j < new.params.length := by simpa using hj2
        have hIdx : positions[j].val =
            (old.params.map paramName).idxOf (paramName new.params[j]) := by
          have hGet := congrArg (fun l => l[j]?) hPos
          simp only [List.getElem?_map, List.getElem?_eq_getElem hjPos,
            List.getElem?_eq_getElem hjNew, Option.map_some, Option.some.injEq] at hGet
          exact hGet
        have hLt : positions[j].val < arguments.length :=
          arity.symm ▸ (paramSlots_length hOld ▸ positions[j].isLt)
        simp only [List.getElem_map, ← hIdx, List.getElem?_eq_getElem hLt, Option.getD_some]

private theorem recover_arguments (names : List String) (distinct : names.Nodup)
    (arguments : List Pattern) (arity : arguments.length = names.length) :
    (names.map fun name => (arguments[names.idxOf name]?).getD (.fvar name)) = arguments := by
  apply List.ext_getElem
  · simp only [List.length_map, arity]
  · intro index inNames inArguments
    simp only [List.getElem_map, distinct.idxOf_getElem]
    simp only [List.getElem?_eq_getElem inArguments, Option.getD_some]

/-- Named replacement is a permutation of actual argument occurrences,
even when several arguments have equal values or share one type. -/
theorem planArgAction_named_occurrences {old new : GrammarRule} {arguments : List Pattern}
    (plan : ReplacementPlan old new)
    (named : namedArguments? old new = true) (arity : arguments.length = old.params.length) :
    (planArgAction plan arguments).Perm arguments := by
  have names := namedArguments_parameter_occurrences named
  have checked := named
  simp only [namedArguments?, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  have distinct := names.nodup checked.2
  rw [planArgAction_named_eq plan named arguments arity Pattern.fvar]
  have mapped := names.map (fun name =>
    (arguments[(old.params.map paramName).idxOf name]?).getD (.fvar name))
  rw [recover_arguments _ distinct arguments (by simpa using arity)] at mapped
  exact mapped

theorem plan_packed_shape {old new : GrammarRule} {name sort : String} {kind : CollType}
    (plan : ReplacementPlan old new) (named : namedArguments? old new = false)
    (shape : new.params = [.simple name (.collection kind (.base sort))]) :
    old.category = new.category ∧ old.params.length = 2 ∧ old.category = sort ∧
      ∀ parameter ∈ old.params, ∃ parameterName, parameter = .simple parameterName (.base sort) := by
  cases plan with
  | permute _ _ _ _ _ hNamed _ _ _ _ _ =>
      exact absurd (named.symm.trans hNamed) (by decide)
  | pack kind' elem' pName' hCat _ hElem hOld hNew =>
      have hEq := hNew.symm.trans shape
      simp only [List.cons.injEq, and_true, TermParam.simple.injEq,
        TypeExpr.collection.injEq, TypeExpr.base.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      have hLen : old.params.length = 2 := by simpa using (paramSlots_length hOld).symm
      refine ⟨hCat, hLen, hElem, ?_⟩
      intro parameter member
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
      have hi2 : i < [ValueSort.expr (.base elem'), ValueSort.expr (.base elem')].length := by
        simpa [hLen] using hi
      have hSort := paramSlots_getElem hOld i hi2
      have hElemSort : [ValueSort.expr (.base elem'), ValueSort.expr (.base elem')][i] = .expr (.base elem') := by
        cases i with
        | zero => rfl
        | succ k =>
            cases k with
            | zero => rfl
            | succ m => omega
      rw [hElemSort] at hSort
      cases hp : old.params[i] with
      | simple pn t =>
          rw [hp] at hSort
          simp only [paramSort?, Option.some.injEq, ValueSort.expr.injEq] at hSort
          exact ⟨pn, congrArg (TermParam.simple pn) hSort⟩
      | abstractionNamed _ _ t =>
          rw [hp] at hSort; cases t <;> simp [paramSort?] at hSort
      | multiAbstractionNamed _ _ t =>
          rw [hp] at hSort
          cases t with
          | arrow d _ => cases d <;> simp [paramSort?] at hSort
          | _ => simp [paramSort?] at hSort

theorem checkReplacementTyping_packed {old new : GrammarRule} {name sort : String} {kind : CollType}
    (checked : checkReplacementTyping old new = true) (named : namedArguments? old new = false)
    (shape : new.params = [.simple name (.collection kind (.base sort))]) :
    old.category = new.category ∧ old.params.length = 2 ∧ old.category = sort ∧
      ∀ parameter ∈ old.params, ∃ parameterName, parameter = .simple parameterName (.base sort) := by
  unfold checkReplacementTyping at checked
  cases h : buildReplacementPlan old new with
  | none => simp [h] at checked
  | some plan => exact plan_packed_shape plan named shape

theorem planArgAction_pack_eq {old new : GrammarRule} {name sort : String} {kind : CollType}
    (plan : ReplacementPlan old new) (named : namedArguments? old new = false)
    (shape : new.params = [.simple name (.collection kind (.base sort))]) (arguments : List Pattern) :
    planArgAction plan arguments = [.collection kind arguments none] := by
  cases plan with
  | permute _ _ _ _ _ hNamed _ _ _ _ _ => exact absurd (named.symm.trans hNamed) (by decide)
  | pack kind' elem' pName' _ _ _ _ hNew =>
      have hEq := hNew.symm.trans shape
      simp only [List.cons.injEq, and_true, TermParam.simple.injEq,
        TypeExpr.collection.injEq, TypeExpr.base.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      rfl

private theorem homogeneous_arguments {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam} {type : TypeExpr}
    (typed : ArgumentsHaveTypes language free bound arguments parameters)
    (homogeneous : ∀ parameter ∈ parameters, ∃ name, parameter = .simple name type) :
    ElementsHaveType language free bound arguments type := by
  induction parameters generalizing arguments with
  | nil => cases typed; exact .nil bound type
  | cons parameter parameters ih =>
    obtain ⟨name, same⟩ := homogeneous parameter List.mem_cons_self
    subst parameter
    cases typed with
    | cons represented parameterTyped argumentTyped rest =>
      have expected := Option.some.inj parameterTyped
      exact .cons (expected.symm ▸ argumentTyped)
        (ih rest (fun p member => homogeneous p (List.mem_cons_of_mem _ member)))

/-- Every verified `ReplacementPlan`, either a typed permutation or homogeneous
binary collection packing, transports the whole typed argument spine. -/
theorem planArgAction_typed {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {old new : GrammarRule} {arguments : List Pattern}
    (plan : ReplacementPlan old new)
    (typed : ArgumentsHaveTypes language free bound arguments old.params) :
    ArgumentsHaveTypes language free bound (planArgAction plan arguments) new.params := by
  cases plan with
  | permute oldSlots newSlots hOld hNew hCat hNamed hBare positions hLen hPos hSorts =>
      let plan' : ReplacementPlan old new :=
        .permute oldSlots newSlots hOld hNew hCat hNamed hBare positions hLen hPos hSorts
      have selected := (plan_named_compatible plan' hNamed).2
      rw [planArgAction_named_eq plan' hNamed arguments typed.length_eq Pattern.fvar, List.map_map]
      change ArgumentsHaveTypes language free bound
        (new.params.map fun parameter =>
          (arguments[(old.params.map paramName).idxOf (paramName parameter)]?).getD (.fvar (paramName parameter)))
        new.params
      have build : ∀ parameters : List TermParam,
          (∀ parameter ∈ parameters, ∃ previous,
            old.params[(old.params.map paramName).idxOf (paramName parameter)]? = some previous ∧
              compatibleParameter? previous parameter = true) →
          ArgumentsHaveTypes language free bound
            (parameters.map fun parameter =>
              (arguments[(old.params.map paramName).idxOf (paramName parameter)]?).getD (.fvar (paramName parameter)))
            parameters := by
        intro parameters
        induction parameters with
        | nil => intro _; exact .nil
        | cons parameter parameters ih =>
          intro sel
          obtain ⟨previous, atParameter, compatible⟩ := sel parameter List.mem_cons_self
          obtain ⟨argument, expected, atArgument, previousType, represented, argumentTyped⟩ :=
            typed.argument_at atParameter
          have parameterType := (compatibleParameter_type compatible).symm.trans previousType
          simpa only [List.map_cons, atArgument, Option.getD_some] using
            ArgumentsHaveTypes.cons ((compatibleParameter_representation compatible argument).mp represented)
              parameterType argumentTyped (ih (fun p member => sel p (List.mem_cons_of_mem _ member)))
      exact build new.params selected
  | pack kind elem pName hCat hNotNamed hElem hOld hNew =>
      let plan' : ReplacementPlan old new := .pack kind elem pName hCat hNotNamed hElem hOld hNew
      have uniform := (plan_packed_shape plan' hNotNamed hNew).2.2.2
      have elements := homogeneous_arguments typed uniform
      rw [planArgAction, hNew]
      exact .cons trivial rfl (.collection elements) .nil

/-- The existing structural algebra action changes exactly unit references.
Its presence and flattening flag are retained. -/
theorem renameUnitReferences_algebra (old new : String) (rule : GrammarRule) :
    (renameUnitReferences old new rule).algebra?.map (·.flatten) = rule.algebra?.map (·.flatten) ∧
      (renameUnitReferences old new rule).algebra?.bind (·.unit) =
        (rule.algebra?.bind (·.unit)).map (renameName old new) := by
  cases algebra : rule.algebra? <;>
    simp [renameUnitReferences, renameUnitInAlgebra, algebra]

theorem recheck_retains_member {items checked : List Item}
    (accepted : recheck items = .ok checked) {item : Item} (member : item ∈ items) : item ∈ checked := by
  unfold recheck at accepted
  cases found : ModuleAlgebra.orderedCheck? items with
  | none => simp [found] at accepted
  | some result =>
    rw [found] at accepted
    have sameResult := Except.ok.inj accepted
    subst result
    have same := ModuleAlgebra.orderedCheck_toFinset items checked found
    apply List.mem_toFinset.mp
    rw [same]
    exact List.mem_toFinset.mpr member

theorem mapM_specItem_mem {old new : GrammarRule} {plan : ReplacementPlan old new} {row : Replacement} :
    ∀ {xs ys : List Item},
      xs.mapM (specItem plan row) = some ys →
      ∀ {x : Item}, x ∈ xs → ∃ y ∈ ys, specItem plan row x = some y
  | [], ys, h, x, hx => nomatch hx
  | a :: as, ys, h, x, hx => by
      simp only [List.mapM_cons, bind, Option.bind, pure] at h
      cases ha : specItem plan row a with
      | none => rw [ha] at h; cases h
      | some b =>
          rw [ha] at h
          cases has : as.mapM (specItem plan row) with
          | none => rw [has] at h; cases h
          | some bs =>
              rw [has] at h; cases h
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact ⟨b, List.mem_cons_self, ha⟩
              · obtain ⟨y, hy, hsy⟩ := mapM_specItem_mem has hmem
                exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

/-- Every retained constructor of the successful producer follows the unit
symbol action, with the same declaration origin and label. Ordered rechecking
does not discard the transported declaration. -/
theorem elaborateReplacement_retains_unit_transport (value : Value) (row : Replacement) {result : Value}
    (accepted : elaborateReplacement value row = .ok result) {item : Item} {rule : GrammarRule}
    (member : item ∈ value.entries) (body : item.body = .term rule)
    (retained : item.label ≠ (.term, row.old)) :
    ∃ image ∈ result.entries, image.origin = item.origin ∧ image.label = item.label ∧
      image.body = .term (renameUnitReferences row.old row.rule.label rule) := by
  obtain ⟨_, _, plan, specItems, _, _, _, _, _, hSpec, hRecheck, _, _⟩ :=
    elaborateReplacement_meets_spec value row accepted
  obtain ⟨image, hMem, hSpecItem⟩ := mapM_specItem_mem hSpec member
  simp only [specItem, retained, ↓reduceIte, body, Option.some.injEq] at hSpecItem
  subst hSpecItem
  exact ⟨_, recheck_retains_member hRecheck hMem, rfl, rfl, rfl⟩

/-- A retained declaration naming the replaced unit names its replacement
after the real producer succeeds. The source origin and label still identify
the same declaration; the flattening choice is preserved. -/
theorem elaborateReplacement_transports_named_unit (value : Value) (row : Replacement) {result : Value}
    (accepted : elaborateReplacement value row = .ok result) {item : Item} {rule : GrammarRule}
    (member : item ∈ value.entries) (body : item.body = .term rule)
    (retained : item.label ≠ (.term, row.old))
    (unit : rule.algebra?.bind (·.unit) = some row.old) :
    ∃ image ∈ result.entries, ∃ target,
      image.origin = item.origin ∧ image.label = item.label ∧ image.body = .term target ∧
      target.algebra?.bind (·.unit) = some row.rule.label ∧
      target.algebra?.map (·.flatten) = rule.algebra?.map (·.flatten) := by
  obtain ⟨image, present, origin, label, mapped⟩ :=
    elaborateReplacement_retains_unit_transport value row accepted member body retained
  have algebra := renameUnitReferences_algebra row.old row.rule.label rule
  refine ⟨image, present, renameUnitReferences row.old row.rule.label rule, origin, label, mapped, ?_, algebra.1⟩
  rw [algebra.2, unit]
  simp [renameName]

end Mettapedia.GSLT.LanguageDef.ModuleSource
